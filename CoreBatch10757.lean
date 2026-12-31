import Packed743.B0036


-- Extended755.E105
section


/-! # Scalar change on a comparison tensor -/
set_option autoImplicit false
noncomputable section
namespace BUFM.Periods.Weil.RationalDescent
open Matrix Module TensorProduct
open scoped Classical TensorProduct
universe u v
set_option maxHeartbeats 4500000
set_option synthInstance.maxHeartbeats 380000
namespace CompareActions
variable {k : Type v} {R S W : Type u} [Field k] [CommRing R] [CommRing S]
    [Algebra k R] [Algebra k S] [AddCommGroup W] [Module k W]

/-- Scalar extension of a change of coordinates, with a simultaneous
change of the period ring. -/
def changeCoefficients (σ : R ≃ₐ[k] S) (T : W ≃ₗ[k] W) :
    (R ⊗[k] W) ≃ₗ[k] (S ⊗[k] W) :=
  TensorProduct.congr σ.toLinearEquiv T

theorem changeCoefficients_tmul (σ : R ≃ₐ[k] S) (T : W ≃ₗ[k] W) (r : R) (x : W) :
    changeCoefficients σ T (r ⊗ₜ[k] x) = σ r ⊗ₜ[k] T x := by
  rw [changeCoefficients,TensorProduct.congr_tmul]
  rfl

theorem changeCoefficients_smul (σ : R ≃ₐ[k] S) (T : W ≃ₗ[k] W)
    (r : R) (x : R ⊗[k] W) :
    changeCoefficients σ T (r • x) = σ r • changeCoefficients σ T x := by
  induction x using TensorProduct.induction_on with
  | zero => rw [smul_zero,map_zero,smul_zero]
  | add x y hx hy => rw [smul_add,map_add,hx,hy,map_add,smul_add]
  | tmul a b =>
    rw [smul_tmul',changeCoefficients_tmul,changeCoefficients_tmul,
      smul_tmul',smul_eq_mul,smul_eq_mul,map_mul]

theorem changeCoefficients_operate (σ : R ≃ₐ[k] R) (T : W ≃ₗ[k] W) (x : R ⊗[k] W) :
    changeCoefficients σ T x = operate σ.toAlgHom T.toLinearMap x := by
  induction x using TensorProduct.induction_on with
  | zero => rw [map_zero,map_zero]
  | add x y hx hy => rw [map_add,hx,hy,map_add]
  | tmul a b => rw [changeCoefficients_tmul,operate_tmul]; rfl

end CompareActions
end BUFM.Periods.Weil.RationalDescent

end

set_option autoImplicit false
noncomputable section
namespace BUFM.Periods.Weil.RationalDescent
open Matrix Module TensorProduct
open scoped Classical TensorProduct
universe u v
set_option maxHeartbeats 4500000
set_option synthInstance.maxHeartbeats 380000
namespace CompareActions
variable {k : Type v} {R S W : Type u} [Field k] [CommRing R] [CommRing S]
    [Algebra k R] [Algebra k S] [AddCommGroup W] [Module k W]

theorem operate_change (σ : R ≃ₐ[k] S) (T : W ≃ₗ[k] W)
    {ρ : R →ₐ[k] R} {γ : S →ₐ[k] S} {m l : End k W}
    (hq : ∀ x, γ (σ x) = σ (ρ x)) (hw : ∀ w, l (T w) = T (m w)) (x : R ⊗[k] W) :
    operate γ l (changeCoefficients σ T x) = changeCoefficients σ T (operate ρ m x) := by
  induction x using TensorProduct.induction_on with
  | zero => rw [map_zero,map_zero,map_zero,map_zero]
  | add x y hx hy => rw [map_add,map_add,hx,hy,map_add,map_add]
  | tmul a b =>
    rw [changeCoefficients_tmul,operate_tmul,operate_tmul,
      changeCoefficients_tmul,hq,hw]

end CompareActions
end BUFM.Periods.Weil.RationalDescent

end
end


-- Extended755.E106
section


/-! # Conjugating both sides of the comparison isomorphism -/
set_option autoImplicit false
noncomputable section
namespace BUFM.Periods.Weil.RationalDescent
open Matrix Module TensorProduct
open scoped Classical TensorProduct
universe u v
set_option maxHeartbeats 4500000
set_option synthInstance.maxHeartbeats 380000
namespace CompareActions
variable {k : Type v} {R S W : Type u} [Field k] [CommRing R] [CommRing S]
    [Algebra k R] [Algebra k S] [AddCommGroup W] [Module k W]
variable {K V : Type u} [Field K] [Algebra K R] [Algebra K S]
    [AddCommGroup V] [Module K V]
    (e : (R ⊗[K] V) ≃ₗ[R] (R ⊗[k] W))
    (σ : R ≃ₐ[k] S) (τ : R ≃ₐ[K] S)
    (h : ∀ r, τ r = σ r) (T : W ≃ₗ[k] W)

/-- Transport an entire comparison isomorphism. The two maps on
coefficients have the same underlying ring equivalence. -/
def transportComparison :
    (S ⊗[K] V) ≃ₗ[S] (S ⊗[k] W) where
  toFun x := changeCoefficients σ T
    (e (changeCoefficients τ.symm (LinearEquiv.refl K V) x))
  invFun y := changeCoefficients τ (LinearEquiv.refl K V)
    (e.symm (changeCoefficients σ.symm T.symm y))
  left_inv x := by
    change changeCoefficients τ _ (e.symm
      ((changeCoefficients σ T).symm (changeCoefficients σ T _))) = x
    rw [LinearEquiv.symm_apply_apply,LinearEquiv.symm_apply_apply]
    exact (changeCoefficients τ (LinearEquiv.refl K V)).apply_symm_apply x
  right_inv y := by
    change changeCoefficients σ T (e
      ((changeCoefficients τ (LinearEquiv.refl K V)).symm
        (changeCoefficients τ (LinearEquiv.refl K V) _))) = y
    rw [LinearEquiv.symm_apply_apply,LinearEquiv.apply_symm_apply]
    exact (changeCoefficients σ T).apply_symm_apply y
  map_add' x y := by rw [map_add,map_add,map_add]
  map_smul' a x := by
    rw [changeCoefficients_smul,map_smul,changeCoefficients_smul,← h,τ.apply_symm_apply]
    rfl

end CompareActions
end BUFM.Periods.Weil.RationalDescent

end

set_option autoImplicit false
noncomputable section
namespace BUFM.Periods.Weil.RationalDescent
open Matrix Module TensorProduct
open scoped Classical TensorProduct
universe u v
set_option maxHeartbeats 4500000
set_option synthInstance.maxHeartbeats 380000
namespace CompareActions
variable {k : Type v} {R S W : Type u} [Field k] [CommRing R] [CommRing S]
    [Algebra k R] [Algebra k S] [AddCommGroup W] [Module k W]
variable {K V : Type u} [Field K] [Algebra K R] [Algebra K S]
    [AddCommGroup V] [Module K V]
    (e : (R ⊗[K] V) ≃ₗ[R] (R ⊗[k] W))
    (σ : R ≃ₐ[k] S) (τ : R ≃ₐ[K] S)
    (h : ∀ r, τ r = σ r) (T : W ≃ₗ[k] W)

theorem value_transport (x : V) :
    value (transportComparison e σ τ h T) x = changeCoefficients σ T (value e x) := by
  change changeCoefficients σ T (e
    (changeCoefficients τ.symm (LinearEquiv.refl K V) (1 ⊗ₜ[K] x))) = _
  rw [changeCoefficients_tmul,map_one,LinearEquiv.refl_apply]
  rfl

end CompareActions
end BUFM.Periods.Weil.RationalDescent

end

set_option autoImplicit false
noncomputable section
namespace BUFM.Periods.Weil.RationalDescent
open Matrix Module TensorProduct
open scoped Classical TensorProduct
universe u v
set_option maxHeartbeats 4500000
set_option synthInstance.maxHeartbeats 380000
namespace CompareActions
variable {k : Type v} {R S W : Type u} [Field k] [CommRing R] [CommRing S]
    [Algebra k R] [Algebra k S] [AddCommGroup W] [Module k W]
variable {K V : Type u} [Field K] [Algebra K R] [Algebra K S]
    [AddCommGroup V] [Module K V]
    (e : (R ⊗[K] V) ≃ₗ[R] (R ⊗[k] W))
    (σ : R ≃ₐ[k] S) (τ : R ≃ₐ[K] S)
    (h : ∀ r, τ r = σ r) (T : W ≃ₗ[k] W)

theorem transport_intertwines
    {ρ : R →ₐ[k] R} {γ : S →ₐ[k] S} {m l : End k W} {U : V → V}
    (hq : ∀ x, γ (σ x) = σ (ρ x)) (hw : ∀ w, l (T w) = T (m w))
    (he : Intertwines e ρ m U) :
    Intertwines (transportComparison e σ τ h T) γ l U := by
  intro x
  rw [value_transport,value_transport,operate_change σ T hq hw,he]

end CompareActions
end BUFM.Periods.Weil.RationalDescent

end
end


-- Extended755.E107
section


/-! # The new embedding of the scalar field -/
set_option autoImplicit false
noncomputable section
namespace BUFM.Periods.Weil.RationalDescent
open Matrix Module TensorProduct
open scoped Classical TensorProduct
universe u v
set_option maxHeartbeats 4500000
set_option synthInstance.maxHeartbeats 380000
namespace CompareActions
variable {k : Type v} {R S W : Type u} [Field k] [CommRing R] [CommRing S]
    [Algebra k R] [Algebra k S] [AddCommGroup W] [Module k W]
variable {K V : Type u} [Field K] [Algebra k K] [AddCommGroup V] [Module K V]
    (b : K →ₐ[k] R)
    (e : letI := b.toAlgebra
         (R ⊗[K] V) ≃ₗ[R] (R ⊗[k] W))
    (σ : R ≃ₐ[k] R) (T : W ≃ₗ[k] W)

/-- The same period ring with the field of constants embedded along
the transport of the original inclusion. -/
def changeConstants :
    letI := (σ.toAlgHom.comp b).toAlgebra
    (R ⊗[K] V) ≃ₗ[R] (R ⊗[k] W) :=
  @transportComparison k R R W _ _ _ _ _ _ _ K V _ b.toAlgebra
    (σ.toAlgHom.comp b).toAlgebra _ _ e σ
    (@AlgEquiv.ofRingEquiv K R R _ _ _ b.toAlgebra (σ.toAlgHom.comp b).toAlgebra
      σ.toRingEquiv (fun _ ↦ rfl)) (fun _ ↦ rfl) T

end CompareActions
end BUFM.Periods.Weil.RationalDescent

end

set_option autoImplicit false
noncomputable section
namespace BUFM.Periods.Weil.RationalDescent
open Matrix Module TensorProduct
open scoped Classical TensorProduct
universe u v
set_option maxHeartbeats 4500000
set_option synthInstance.maxHeartbeats 380000
namespace CompareActions
variable {k : Type v} {R S W : Type u} [Field k] [CommRing R] [CommRing S]
    [Algebra k R] [Algebra k S] [AddCommGroup W] [Module k W]
variable {K V : Type u} [Field K] [Algebra k K] [AddCommGroup V] [Module K V]
    (b : K →ₐ[k] R)
    (e : letI := b.toAlgebra
         (R ⊗[K] V) ≃ₗ[R] (R ⊗[k] W))
    (σ : R ≃ₐ[k] R) (T : W ≃ₗ[k] W)

theorem changeConstants_intertwines
    {ρ γ : R →ₐ[k] R} {m l : End k W} {U : V → V}
    (hq : ∀ x, γ (σ x) = σ (ρ x)) (hw : ∀ w, l (T w) = T (m w))
    (he : letI := b.toAlgebra
          Intertwines e ρ m U) :
    letI := (σ.toAlgHom.comp b).toAlgebra
    Intertwines (changeConstants b e σ T) γ l U :=
  @transport_intertwines k R R W _ _ _ _ _ _ _ K V _ b.toAlgebra
    (σ.toAlgHom.comp b).toAlgebra _ _ e σ
    (@AlgEquiv.ofRingEquiv K R R _ _ _ b.toAlgebra (σ.toAlgHom.comp b).toAlgebra
      σ.toRingEquiv (fun _ ↦ rfl)) (fun _ ↦ rfl) T ρ γ m l U hq hw he

end CompareActions
end BUFM.Periods.Weil.RationalDescent

end
end
