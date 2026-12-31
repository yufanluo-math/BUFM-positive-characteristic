import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
import KummerDescent

/-! # From approximately additive p-adic functions to torsion characters -/

set_option autoImplicit false
noncomputable section
namespace BUFM.Motion.Kummer
open scoped Classical
open IntermediateField
universe u v w
set_option maxHeartbeats 1350000
set_option linter.unusedSectionVars false
variable {K : Type u} [Field K] {L : Type v} [Field L] [Algebra K L] [IsGalois K L]

variable {p d e k : ℕ} [hp : Fact p.Prime]

open PadicInt
def exponent (d : ℕ) (a : ℤ_[p]) := (toZModPow d a).val

theorem exp_repr (d : ℕ) (a : ℤ_[p]) :
    toZModPow d (exponent d a : ℤ_[p]) = toZModPow d a := by
  rw [map_natCast,exponent,ZMod.natCast_zmod_val]

theorem trivial {a : ℤ_[p]} :
    toZModPow d a = 0 ↔ (p:ℤ_[p])^d ∣ a := by
  rw [← RingHom.mem_ker,ker_toZModPow,Ideal.mem_span_singleton]

theorem exp_approx (d : ℕ) (a : ℤ_[p]) :
    (p:ℤ_[p])^d ∣ (exponent d a:ℤ_[p]) - a := by
  rw [← trivial,map_sub,exp_repr,sub_self]

theorem exp_same {z : K} (h : IsPrimitiveRoot z (p^d)) {a b : ℕ}
    (he : (a : ZMod (p^d)) = b) : z^a = z^b := by
  have ht := (ZMod.natCast_eq_natCast_iff _ _ _).mp he
  change a % (p^d) = b % (p^d) at ht
  rw [h.eq_orderOf] at ht
  rw [← pow_mod_orderOf z a,ht,pow_mod_orderOf]

theorem exp_sum {z : K} (h : IsPrimitiveRoot z (p^d)) (a b c : ℤ_[p])
    (he : toZModPow d c = toZModPow d a + toZModPow d b) :
    z^exponent d c = z^exponent d a*z^exponent d b := by
  rw [← pow_add]
  apply exp_same h
  simp only [exponent,Nat.cast_add,ZMod.natCast_zmod_val,he]

theorem kill {z : K} (h : IsPrimitiveRoot z (p^d)) {a : ℤ_[p]} (hd : e ≤ d)
    (hk : (z^exponent d a)^(p^(d-e)) = 1) : (p:ℤ_[p])^e ∣ a := by
  rw [← pow_mul,h.pow_eq_one_iff_dvd] at hk
  have H : p^e ∣ exponent d a := by
    have hz : p^e*p^(d-e) = p^d := by rw [← pow_add,Nat.add_sub_of_le hd]
    exact Nat.dvd_of_mul_dvd_mul_right (pow_pos hp.out.pos _) (hz.symm ▸ hk)
  have hh := dvd_trans (pow_dvd_pow (p:ℤ_[p]) hd) (exp_approx d a)
  have hy : (p:ℤ_[p])^e ∣ (exponent d a:ℤ_[p]) := by
    rw [← Nat.cast_pow]
    exact Nat.cast_dvd_cast H
  simpa using dvd_sub hy hh

end BUFM.Motion.Kummer
end




set_option autoImplicit false
noncomputable section
namespace BUFM.Motion.Kummer
open scoped Classical
open IntermediateField
universe u v w
set_option maxHeartbeats 1350000
set_option linter.unusedSectionVars false
variable {K : Type u} [Field K] {L : Type v} [Field L] [Algebra K L] [IsGalois K L]

variable {p d e k : ℕ} [hp : Fact p.Prime]

variable {G : Type w} [Group G] {f : G → ℚ_[p]} {z : K}
open PadicInt

def cut (hf : ∀ g, ‖f g‖ ≤ 1) (g : G) : ℤ_[p] := ⟨f g,hf g⟩

def Defect (d : ℕ) (f : G → ℚ_[p]) : Prop :=
  ∀ g h, Small d (f (g*h)-f g-f h)

theorem sum (hf : ∀ g, ‖f g‖ ≤ 1) (h : Defect d f) (g k : G) :
    toZModPow d (cut hf (g*k)) = toZModPow d (cut hf g)+toZModPow d (cut hf k) := by
  have hh : Small d ((↑(cut hf (g*k)-cut hf g-cut hf k) : ℚ_[p])) := by
    rw [PadicInt.coe_sub,PadicInt.coe_sub]
    exact h _ _
  have ht := trivial.mpr (small_coe.mp hh)
  rw [map_sub,map_sub,sub_sub,sub_eq_zero] at ht
  exact ht

def symbol (hz : IsPrimitiveRoot z (p^d)) (hf : ∀ g, ‖f g‖ ≤ 1) (hd : Defect d f) :
    G →* Kˣ where
  toFun g := Units.mk0 (z^exponent d (cut hf g))
    (pow_ne_zero _ (hz.ne_zero (pow_ne_zero _ hp.out.ne_zero)))
  map_one' := by
    apply Units.ext
    change z^exponent d (cut hf 1) = 1
    have he := sum hf hd 1 1
    rw [one_mul] at he
    have h := (ZMod.val_eq_zero _).mpr (show toZModPow d (cut hf 1) = 0 by
      exact (add_left_cancel ((add_zero _).trans he)).symm)
    rw [exponent,h,pow_zero]
  map_mul' g h := Units.ext (exp_sum hz _ _ _ (sum hf hd _ _))

theorem symbol_apply (hz : IsPrimitiveRoot z (p^d)) (hf : ∀ g, ‖f g‖ ≤ 1) (hd : Defect d f)
    (g : G) : (symbol hz hf hd g:K) = z^exponent d (cut hf g) := rfl

theorem symbol_range (hz : IsPrimitiveRoot z (p^d)) (hf : ∀ g, ‖f g‖ ≤ 1) (hd : Defect d f) :
    (Set.range (symbol hz hf hd)).Finite := by
  let u : Kˣ := Units.mk0 z (hz.ne_zero (pow_ne_zero _ hp.out.ne_zero))
  apply (Set.finite_range (fun a : ZMod (p^d) ↦ u^a.val)).subset
  rintro _ ⟨g,rfl⟩
  refine ⟨toZModPow d (cut hf g),Units.ext ?_⟩
  simp [u, symbol_apply,exponent]

end BUFM.Motion.Kummer
end




set_option autoImplicit false
noncomputable section
namespace BUFM.Motion.Kummer
open scoped Classical
open IntermediateField
universe u v w
set_option maxHeartbeats 1350000
set_option linter.unusedSectionVars false
variable {K : Type u} [Field K] {L : Type v} [Field L] [Algebra K L] [IsGalois K L]

variable {p d e k : ℕ} [hp : Fact p.Prime]

variable {G : Type w} [Group G] {f : G → ℚ_[p]} {z : K}
open PadicInt

variable (hz : IsPrimitiveRoot z (p^d)) (hf : ∀ g, ‖f g‖ ≤ 1) (hd : Defect d f)

theorem symbol_power (g : G) : (symbol hz hf hd g:K)^(p^d) = 1 := by
  rw [symbol_apply,pow_right_comm,hz.pow_eq_one,one_pow]

theorem decay {g : G} (he : e ≤ d)
    (h : (symbol hz hf hd g:K)^(p^(d-e)) = 1) : Small e (f g) :=
  (small_coe (x:=cut hf g)).mpr (kill hz he h)

theorem symbol_one (g : G) : symbol hz hf hd g = 1 ↔ Small d (f g) := by
  constructor
  · intro h
    exact decay hz hf hd le_rfl (g:=g) (by rw [h,Units.val_one,one_pow])
  intro h
  have ht := trivial.mpr ((small_coe (x:=cut hf g)).mp h)
  apply Units.ext
  rw [symbol_apply,exponent,ht,ZMod.val_zero,pow_zero,Units.val_one]

theorem symbol_open [TopologicalSpace G] (h : Continuous f) :
    IsOpen ((symbol hz hf hd).ker : Set G) := by
  have e : ((symbol hz hf hd).ker : Set G) = f ⁻¹' Metric.closedBall 0 ((p:ℝ)^(-(d:ℤ))) := by
    ext g
    rw [SetLike.mem_coe,MonoidHom.mem_ker,symbol_one,Set.mem_preimage,Metric.mem_closedBall,
        dist_zero_right]
    rfl
  rw [e]
  exact (IsUltrametricDist.isOpen_closedBall _ (zpow_ne_zero _
    (Nat.cast_ne_zero.mpr hp.out.ne_zero))).preimage h

theorem symbol_conjugate {m : ℤ_[p]} (s : K →+* K) (hs : s z = z^exponent d m)
    {t u : G} (h : (m:ℚ_[p])^k * f u = f t) :
    s (symbol hz hf hd t : K) = (symbol hz hf hd u : K)^exponent d (m^(k+1)) := by
  have ht : m^k*cut hf u = cut hf t := PadicInt.ext (by rw [coe_mul,coe_pow];exact h)
  rw [symbol_apply,symbol_apply,map_pow,hs,← pow_mul,← pow_mul]
  apply exp_same hz
  simp only [exponent,Nat.cast_mul,ZMod.natCast_zmod_val,← map_mul]
  rw [← ht,pow_succ]
  congr 1
  ring

end BUFM.Motion.Kummer
end



set_option autoImplicit false
noncomputable section
namespace BUFM.Motion.Kummer
open scoped Classical
open IntermediateField
universe u v w
set_option maxHeartbeats 1350000
set_option linter.unusedSectionVars false
variable {K : Type u} [Field K] {L : Type v} [Field L] [Algebra K L] [IsGalois K L]

variable {p d : ℕ} [hp : Fact p.Prime]
theorem approx {C : Type w} [NormedField C] (j : ℚ_[p] →+* C)
    (hj : ∀ x, ‖j x‖ = ‖x‖) (u : ℤ_[p]) :
    ‖(exponent d u:C) - j (u:ℚ_[p])‖ ≤ ‖((p^d:ℕ):C)‖ := by
  have h := small_coe.mpr (exp_approx d u)
  unfold Small at h
  rw [PadicInt.coe_sub,PadicInt.coe_natCast] at h
  rw [← map_natCast j,← map_sub,hj,← map_natCast j,hj,Nat.cast_pow,norm_pow,
    BUFM.Sen.Rational.norm_p,inv_pow]
  rwa [zpow_neg,zpow_natCast] at h

end BUFM.Motion.Kummer
end



#print axioms BUFM.Motion.Kummer.symbol_conjugate
#print axioms BUFM.Motion.Kummer.decay

