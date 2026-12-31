import Mathlib.Algebra.Field.ULift
import CoreBatch00635
import CoreBatch00755






/-! # A pointwise analytic comparison for every finite étale algebra over the punctured line -/
noncomputable section
namespace BUFM.OpenLine
open Set Topology Filter Polynomial Module
open scoped Classical
universe u v w
set_option maxHeartbeats 2800000
set_option synthInstance.maxHeartbeats 390000
variable {K R A : Type u} [Field K] [CommRing R] [CommRing A]
    [Algebra K R] [Algebra K[X] R] [IsScalarTower K K[X] R]
    [Algebra R A] [Algebra K A] [IsScalarTower K R A]
    {m : ℕ} [IsLocalization.Away ((X : K[X]) ^ m - 1) R]
namespace Param

variable [Algebra K ℂ] {Y : Type u} [TopologicalSpace Y] {S : Set ℂ}
    (f : Y ≃ (A →ₐ[K] ℂ)) (p : Y → S) (ht : ∀ y, f y (t K R A) = (p y).val)
    (hs : ∀ z, z ∈ S ↔ divisor m z ≠ 0)
    (he : IsEmbedding (fun y ↦ (f y : A → ℂ)))
    [cl : IsAlgClosed (ULift.{u} ℂ)] [IsDomain R] [Module.Finite R A] [Module.Flat R A] [Algebra.Etale R A]

include cl ht hs in
theorem degree (z : S) :
    Finite (Over p z) ∧ Nat.card (Over p z) = finrank R A := by
  obtain ⟨I,⟨e⟩⟩ := below f p ht ((hs _).mp z.property)
  haveI := free (K:=K) (R:=R) (A:=A) (m:=m)
  haveI : Finite (Over p z) := Finite.of_injective e e.injective
  letI := Fintype.ofFinite (Over p z)
  refine ⟨inferInstance,?_⟩
  have hd := (BUFM.PositiveBG.LinePaths.GeometricPoints.functions e).toLinearEquiv.finrank_eq
  rw [finrank_baseChange,finrank_pi] at hd
  exact (Nat.card_eq_fintype_card.trans hd.symm)

include cl ht hs he in
theorem complex_points :
    IsCoveringMap p ∧ ∀ T : Set Y, IsClopen T →
      ∃ e : TensorProduct K A ℂ, IsIdempotentElem e ∧ ∀ x, x ∈ T ↔ geom (f x) e = 1 := by
  haveI := he.t2Space
  have hd := degree f p ht hs
  have H := sheets f p ht hs he (fun z ↦ (hd z).1)
    fun z w ↦ (hd z).2.trans (hd w).2.symm
  exact ⟨H.cover,clopen f p ht hs he H⟩

end Param

end BUFM.OpenLine
end
