import DyadRegular
import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup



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

abbrev SL (k : Type v) [Field k] := Matrix.SpecialLinearGroup (Fin 2) k

def sub (H : Subgroup (SL k)) : Rep H k where
  a := {
    toFun := fun x ↦ x.val.val
    map_one' := rfl
    map_mul' := fun _ _ ↦ rfl }
  inj := fun _ _ h ↦ Subtype.ext (Subtype.ext h)
  det := fun x ↦ x.val.property

theorem odd_dvd {m n : ℕ} (h : Odd n) (e : m ∣ n) : Odd m :=
  Nat.not_even_iff_odd.mp fun d ↦ Nat.not_even_iff_odd.mpr h
    (even_iff_two_dvd.mpr ((even_iff_two_dvd.mp d).trans e))

theorem odd_matrix [Finite G] (h : Odd (Nat.card G)) (f : G →* M₂ k) (x y : G) :
    f x * f y = f y * f x := by
  obtain ⟨r,hr⟩ := h
  let w (g : G) := (f g).det^r
  have d (g : G) : w g ^ 2 * (f g).det = 1 := by
    rw [show w g = _ from rfl, ← pow_mul,mul_comm r 2,← pow_succ,← hr,← det_pow,← map_pow,
      pow_card_eq_one',map_one,det_one]
  let p : G →* SL k :=
    { toFun := fun g ↦ ⟨w g • f g, by rw [det_smul,Fintype.card_fin,d]⟩
      map_one' := by
        apply Subtype.ext
        change w 1 • f 1 = (1:M₂ k)
        simp [w]
      map_mul' := fun a b ↦ by
        apply Subtype.ext
        change w (a*b) • f (a*b) = (w a • f a)*(w b • f b)
        simp only [w,map_mul,det_mul,mul_pow,smul_mul_assoc,mul_smul_comm,smul_smul]
        rw [mul_comm] }
  haveI : Finite p.range := Finite.of_surjective _ p.rangeRestrict_surjective
  have e := (sub p.range).abelian (odd_dvd (show Odd (Nat.card G) from ⟨r,hr⟩)
    (Subgroup.card_range_dvd p)) (p.rangeRestrict x) (p.rangeRestrict y)
  have a : (w x • f x)*(w y • f y) = (w y • f y)*(w x • f x) :=
    congrArg (fun g : p.range ↦ g.val.val) e
  rw [smul_mul_assoc,mul_smul_comm,smul_smul,smul_mul_assoc,mul_smul_comm,
    smul_smul,mul_comm (w y)] at a
  have z (g) : w g ≠ 0 := fun h ↦ by have := d g;rw [h] at this;simp at this
  exact (smul_right_injective _ (mul_ne_zero (z x) (z y))) a

end BUFM.Dwork.Pencils.Dyad
end

