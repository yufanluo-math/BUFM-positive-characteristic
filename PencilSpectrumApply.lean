import CoreBatch18200
import PencilSpectrumUnits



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
open Matrix Finset Module BUFM.PositiveBG BUFM.Primes
open RealCohomology RealCohomology.Transvection
open IntegralPencil IntegralPencil.RealLabels
open BUFM.Dwork.Fermat BUFM.Dwork.DualPair.Integral BUFM.Dwork.DualPair.Integral.Diagonal
open SinglePlace SinglePlace.Middle Control.Adeles.Pieces
open Mirror Transvection.Slice Descent.ProjectiveBetti
open SinglePlace.BaseChange.Satake.Cuspidal.LocalWD
namespace MirrorArithmetic
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 520000
variable {K E L : Type u} [Field K] [CharZero K] [Field E] [Field L] [CharZero L]
    {m n : ℕ} [NeZero m] (Y : IntegralPencil.Reversal m K)
    {ω : AlgebraicClosure K} (hω : IsPrimitiveRoot ω m)
    (ho : Odd m) (he : Even n) (hd : n+2 < m)

open Ordinary
variable {p : ℕ} [Fact p.Prime] [IsAlgClosed E] [IsAlgClosed L]
    (ρ : rootsOfUnity m (AlgebraicClosure K) ≃* rootsOfUnity m E)
    (j : AlgebraicClosure K →+* L) (b : ℚ_[p] →+* L)

def actionAt (p : ℕ) [Fact p.Prime] : Matrix Y.L.W Y.L.W ℚ_[p] :=
  Fermat.fermatEnd Y.L (cardinal_unit ℚ_[p] _ _ _) ρ p

theorem action_map :
    (actionAt Y ρ p).map b =
      Fermat.fermatEnd Y.L (cardinal_unit L _ _ _) ρ p :=
  Fermat.fermatEnd_map Y.L _ ρ _ b p

include ho he hd in
theorem idempotent_and_trace {A : Matrix Y.L.W Y.L.W ℚ_[p]}
    (hA : A.map b = (Y.betti.stalk L).projector hω (Betti.chosenAt j hω) n) :
    A*A = A ∧ A.trace = (n:ℚ_[p]) := by
  constructor
  · apply Matrix.map_injective b.injective
    change (A*A).map b = A.map b
    rw [Matrix.map_mul,hA,← Betti.projectorAt j hω Y.betti n]
    have heq : (Y.betti.stalk (AlgebraicClosure K)).projector hω (Betti.chosen hω) n =
        (Actual.flip hω hd Y.betti).idempotent :=
      (Actual.flip hω hd Y.betti).real_sum (Mirror.evaluation hω (Betti.chosen_primitive hω))
    erw [heq,← _root_.map_mul,(Actual.flip hω hd Y.betti).idem]
    rfl
  · apply b.injective
    rw [Fourier.map_trace, _root_.map_natCast]
    have h : Y.betti.multiplicity hω n :=
      (((Y.ranked hω).complex hω).betti hω).count hω ho he hd
    exact (congrArg Matrix.trace hA).trans (Betti.traceAt j hω h hd)

include ho he hd in
theorem scalar_columns {A : Matrix Y.L.W Y.L.W ℚ_[p]}
    {F : Type u} [Field F] [Fintype F]
    (e : F ≃+* ZMod p) (r : F →+* E) (d : m ∣ Fintype.card F - 1)
    (hA : A.map b = (Y.betti.stalk L).projector hω (Betti.chosenAt j hω) n)
    (hc : Commute (actionAt Y ρ p) A) :
    ∃ (z : Fin n → ℤ_[p]ˣ) (V : Matrix Y.L.W (Fin n) ℚ_[p]) (D : Matrix (Fin n) Y.L.W ℚ_[p]),
      D * V = 1 ∧ V * D = A ∧
      actionAt Y ρ p * V = V * diagonal fun i ↦
        algebraMap ℤ_[p] ℚ_[p] (z i).val * (p:ℚ_[p])^(Mirror.width m n + i.val) := by
  obtain ⟨h₀,ht⟩ := idempotent_and_trace Y hω ho he hd j b hA
  obtain ⟨c,z,hz⟩ := rational_spectrum e j ρ b r d ho he hd Equiv.ulift.{u}
  refine ⟨z,eigen_frame h₀ ht (slope_injective z (Mirror.width m n)) ?_⟩
  intro i
  obtain ⟨x,hx,hφ⟩ := projected_scalar Y hω ho he hd j (c i) ρ p
  apply joint_eigen b h₀ hc (x:=x)
  · rw [hA]
    exact hx
  · rw [action_map,← hz i]
    exact hφ


end MirrorArithmetic
end BUFM.PoleProof
end

