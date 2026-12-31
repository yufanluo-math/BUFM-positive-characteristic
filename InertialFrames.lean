import ActionOnCp
import CoreBatch10201




/-! # The actual period coordinates of a rational representation on inertia -/

noncomputable section
namespace BUFM.Sen.Concrete
set_option maxHeartbeats 3600000
set_option synthInstance.maxHeartbeats 180000
set_option linter.unusedSectionVars false
open BUFM.PositiveBG
open BUFM.PositiveBG.SinglePlace.Hodge TateFixed Inertial RationalSen
open BUFM.PositiveBG.Crystalline.Rational OverUnramified
open BUFM.Periods.Weil.Splitting.Spectral.Unprojected
open BUFM.Sen BUFM.FixedField
open scoped Classical
attribute [local instance] cpBase
variable {p : ℕ} [hp : Fact p.Prime] {M : IntermediateField ℚ_[p] (A p)}
attribute [local instance] compact_full compact ultra
variable [FiniteDimensional ℚ_[p] M]
open Module
open scoped TensorProduct
variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℚ_[p] X] [FiniteDimensional ℚ_[p] X]
variable (r : group M →* Module.End ℚ_[p] X)
    (hr : Continuous (fun y : group M × X ↦ r y.1 y.2))
    {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (e : Basis ι ℚ_[p] X) (b : Basis κ (C p) (C p ⊗[ℚ_[p]] X))

def inverseSystem : Sen.Rational.System (group M) ι p where
  M g := LinearMap.toMatrixAlgEquiv e (r g⁻¹)
  one := by rw [inv_one,map_one,map_one]
  op g h := by rw [mul_inv_rev,map_mul,map_mul]
  cont i j := by
    simp_rw [LinearMap.toMatrixAlgEquiv_apply]
    exact (e.coord i).continuous_of_finiteDimensional.comp
      (hr.comp (continuous_inv.prodMk (continuous_const (y:=e j))))

def frame (hb : ∀ j, b j ∈ fixedVectors (standardCp p) M r) :
    Sen.Rational.Frame (inverseSystem r hr e) (scalars M) κ where
  T := (e.baseChange (C p)).toMatrix b
  S := b.toMatrix (e.baseChange (C p))
  TS := Basis.toMatrix_mul_toMatrix_flip _ _
  ST := Basis.toMatrix_mul_toMatrix_flip _ _
  period g :=
    Tensor.period e (r g⁻¹) (r g) (by rw [← map_mul,inv_mul_cancel,map_one])
      (auto (standardCp p) g.val) b (fun i ↦ hb i g)

include hr e b in
theorem finite_of_basis (hb : ∀ j, b j ∈ fixedVectors (standardCp p) M r) :
    (Set.range r).Finite := by
  obtain ⟨R,V,hz⟩ := roots M
  have hf := (frame r hr e b hb).finite R hz (sq_nonneg _) (ax M)
  refine (hf.image (LinearMap.toMatrixAlgEquiv e).symm).subset ?_
  rintro _ ⟨g,rfl⟩
  exact ⟨_,⟨g⁻¹,rfl⟩,by
    change (LinearMap.toMatrixAlgEquiv e).symm ((LinearMap.toMatrixAlgEquiv e) (r (g⁻¹)⁻¹)) = r g
    rw [AlgEquiv.symm_apply_apply,inv_inv]⟩

end BUFM.Sen.Concrete
end
