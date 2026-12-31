import CoreBatch00668
import CoreBatch00604




/-! # Normalized factors and a matrix criterion for Weil parameters -/

noncomputable section
namespace BUFM.PositiveBG.DeligneSL.Chains
open Module Strings
open scoped Classical
universe u v
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 350000
variable {V : Type v} [AddCommGroup V] [Module ℂ V]
    {G : Type u} [Group G] {ρ : G →* Module.End ℂ V} {N : Module.End ℂ V}
    {q : G →* ℂˣ} {m j : ℕ}

open Matrix
variable {n : ℕ}

theorem half_square (a : ℂˣ) (e : ℤ) :
    ((a ^ e)⁻¹).val ^ 2 = (a.val ^ 2) ^ (-e) := by
  rw [← _root_.zpow_neg,← Units.val_pow_eq_pow_val,← zpow_natCast,← _root_.zpow_mul,
    mul_comm (-e),_root_.zpow_mul,zpow_natCast,Units.val_zpow_eq_zpow_val,Units.val_pow_eq_pow_val]

theorem conjugates (r : G →* GL (Fin n) ℂ) (M : Matrix (Fin n) (Fin n) ℂ)
    (h : ∀ g, (r g).val * M * (r g).inv = (q g).val ^ 2 • M) :
    covariance ((linearize n).comp r) (Matrix.toLin' M) q := by
  intro g v
  have he := congrArg (fun A ↦ A * (r g).val) (h g)
  dsimp only at he
  rw [Matrix.mul_assoc,Units.inv_val,Matrix.mul_one,Matrix.smul_mul] at he
  change (r g).val *ᵥ (M *ᵥ v) = (q g).val ^ 2 • (M *ᵥ ((r g).val *ᵥ v))
  rw [mulVec_mulVec,he,Matrix.smul_mulVec_assoc,mulVec_mulVec]

theorem from_inertia {I : Type u} [Group I] (i : I →* G) (a : G)
    (hn : ∀ g t, ∃ s, i s = g * i t * g⁻¹)
    (hg : ∀ B : Subgroup G, (∀ t, i t ∈ B) → a ∈ B → ∀ g, g ∈ B)
    (r : G →* GL (Fin n) ℂ) (M : Matrix (Fin n) (Fin n) ℂ)
    (hf : (Set.range (r.comp i)).Finite) (ha : Module.End.IsSemisimple (Matrix.toLin' (r a).val))
    (hN : IsNilpotent M)
    (h : ∀ g, (r g).val * M * (r g).inv = (q g).val ^ 2 • M) :
    ∃ Φ : G × Two →* GL (Fin n) ℂ,
      polynomial Φ ∧ (∀ g, r g = Φ (g,torus (q g))) ∧ Differential Φ M :=
  in_matrices r M (conjugates r M h) (split_on_image (linearize n) r i a hn hg hf ha) hN

end BUFM.PositiveBG.DeligneSL.Chains
end
