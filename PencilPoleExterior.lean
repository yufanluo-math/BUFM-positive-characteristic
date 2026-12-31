import CoreBatch19250


set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 320000
set_option Elab.async false
set_option linter.unusedSectionVars false
set_option maxRecDepth 3800
noncomputable section
namespace BUFM.PoleProof
universe u v w
open scoped Classical
open Function
open BUFM.PositiveBG BUFM.Reduction BUFM.Primes NumberField
open LinePaths.GeometricLine LinePaths.GeometricLine.Base
open LinePaths.GeometricLine.Base.GeometricPoint
open scoped TensorProduct Polynomial
open CategoryTheory CategoryTheory.PreGaloisCategory
open Specialization.RadicalCover.Generic.Splitting
open IntegralLine
namespace Pole
variable {K : Type u} [Field K] [NumberField K]
    {m p : ℕ} [NeZero m] [Fact p.Prime] {U : Base K m}
    {P : PointedLine K m}

open Meridians Meridians.ComplexPoints PadicInt PlaceRing
open BUFM.PositiveBG.Based CharacterPair
open IntegralLine.SeparateLevels IntegralLine.SeparateLevels.Levels
open IntegralLine.SeparateLevels.Levels.Transport
variable {β : AlgebraicClosure K →+* ℂ} {s : Compass.AnalyticAt β m}
    {hm : 2 < m} {W L : Type u} [Fintype W] [DecidableEq W] [Field L] [NumberField L] [Algebra K L]
    {V : Compass.Integral m W} {T : Levels β V p} {A : FiniteMonodromy P.Γ W p}
    {v : Place L} {t : L}
set_option maxHeartbeats 3200000
open CyclicCover Matrix

theorem exterior {G H : Type u} [Group G] [Group H]
    (f : G →* H) (v : ZMod m → G) (B C : H) (hb : B^m = 1)
    (ha : ∀ j : ℕ, f (v j) = B^j * C * (B^j)⁻¹) :
    f (transport v ⟨infinity^m,closed_after m⟩) = (C⁻¹ * B)^m := by
  have e (j : ℕ) (g : G) :
      f (lift v (infinity^j) ((j:ZMod m),g)).2 =
        (C⁻¹ * B)^j * ((B^j)⁻¹ * f g) := by
    induction j generalizing g with
    | zero => simp
    | succ j ih =>
      rw [pow_succ,map_mul,Equiv.Perm.mul_apply,lift_infinity,Nat.cast_succ,add_sub_cancel_right,
        ih,map_mul,map_inv,ha,pow_succ,pow_succ]
      group
  have hf := e m 1
  rw [ZMod.natCast_self,hb,map_one,inv_one,mul_one,mul_one] at hf
  exact hf

theorem circle (e : marks T s hm P A) {M : ZMod m → Matrix W W ℤ} (hv : V.Acts M)
    (i : ZMod m) :
    A.action (((Compass.standard P s hm).realize.circles P i).val) =
      (Int.castRingHom ℤ_[p]).mapMatrix (M i) := by
  apply FiniteMonodromy.ext_integral
  intro a
  by_cases ha : 0 < a
  · rw [A.reduce,e.circle hv ha]
    exact Matrix.ext (fun x y ↦ (map_intCast (toZModPow (p:=p) a) (M i x y)).symm)
  obtain rfl : a = 0 := Nat.eq_zero_of_not_pos ha
  haveI : Subsingleton (ZMod (p^0)) := by rw [pow_zero]; infer_instance
  exact Subsingleton.elim _ _

theorem orbit (e : marks T s hm P A) (B C : GL W ℤ)
    (hb : B.val^m = 1) (hr : V.Rotates B.val) (hc : ∀ v, V.turn 0 v = C.val *ᵥ v) :
    A.action (around P s hm).val =
      (Int.castRingHom ℤ_[p]).mapMatrix (((C⁻¹).val * B.val)^m) := by
  let v := (Compass.standard P s hm).realize.circles P
  let f := (A.action.comp P.pr.ker.subtype).toHomUnits
  let R := GeneralLinearGroup.map (Int.castRingHom ℤ_[p]) (n:=W)
  have hb' : B^m = 1 := Units.ext (by rw [Units.val_pow_eq_pow_val,hb];rfl)
  have ha (j : ℕ) : f (v j) = R B ^ j * R C * (R B ^ j)⁻¹ := by
    have hj : B^(j:ZMod m).val = B^j := by
      rw [ZMod.val_natCast]
      conv_rhs => rw [← Nat.mod_add_div j m,pow_add,pow_mul,hb',one_pow,mul_one]
    rw [← map_pow,← hj,← map_inv,← map_mul,← map_mul]
    apply Units.ext
    have hv := hr.all hb hc
    have hi := hr.orbit (B⁻¹).val B.val_inv hv (j:ZMod m)
    have hh := circle e hv (j:ZMod m)
    rw [hi,ZMod.val_zero,neg_zero,ZMod.val_zero,pow_zero,one_mul,mul_one] at hh
    simpa only [Units.val_mul,Units.val_pow_eq_pow_val,← inv_pow] using hh
  have h := exterior f v (R B) (R C) (by rw [← map_pow,hb',map_one]) ha
  rw [← map_inv,← map_mul,← map_pow] at h
  have h' := congrArg Units.val h
  change A.action _ = (Int.castRingHom ℤ_[p]).mapMatrix (((C⁻¹ * B)^m).val) at h'
  rw [Units.val_pow_eq_pow_val,Units.val_mul] at h'
  exact h'

end Pole
end BUFM.PoleProof
end

