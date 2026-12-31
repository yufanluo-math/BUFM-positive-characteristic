import PencilSpectrumFrame
import Mathlib.NumberTheory.Padics.PadicIntegers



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
open Matrix Module Finset
namespace Ordinary
variable {F : Type v} {C : Type w} [Field F] [Field C]
    {W : Type u} [Fintype W] [DecidableEq W] {n : ℕ}
    {A Φ : Matrix W W F} {a : F}
    (b : F →+* C)

variable {p d : ℕ} [Fact p.Prime]

theorem slope_injective (a : Fin n → ℤ_[p]ˣ) (d : ℕ) :
    Injective fun i ↦ algebraMap ℤ_[p] ℚ_[p] (a i).val * (p:ℚ_[p])^(d+i.val) := by
  intro i k h
  have he := congrArg norm h
  have hn (i : Fin n) : ‖algebraMap ℤ_[p] ℚ_[p] (a i).val‖ = 1 :=
    PadicInt.norm_units _
  have hp : 1 < (p:ℝ) := by exact_mod_cast (Fact.out : p.Prime).one_lt
  dsimp only at he
  rw [norm_mul,norm_mul,hn,hn,one_mul,one_mul,padicNormE.norm_p_pow,padicNormE.norm_p_pow,
    zpow_right_inj₀ (zero_lt_one.trans hp) hp.ne'] at he
  exact Fin.ext (by omega)

end Ordinary
end BUFM.PoleProof
end

