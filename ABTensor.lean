import ABPair
import CoreBatch00642




set_option autoImplicit false
noncomputable section
open scoped Classical
open Module
namespace BUFM.LLC
universe u v w
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 300000
set_option linter.unusedSectionVars false


open Jacquet Jacquet.Factors Layers TensorProduct
open scoped TensorProduct
namespace Factor
variable {K : Type u} [Field K] {X H : Side.{u} → Type u}
    [∀ i, AddCommGroup (X i)] [∀ i, Module K (X i)] [∀ i, Group (H i)]

abbrev a₀ : Side.{u} := ⟨false⟩
abbrev a₁ : Side.{u} := ⟨true⟩

def pairData (x : X a₀) (y : X a₁) : ∀ i, X i
| ⟨false⟩ => x
| ⟨true⟩ => y

theorem pair_left (x : X a₀) (y : X a₁) (v : X a₀) :
    Function.update (pairData x y) a₀ v = pairData v y := by
  funext i
  rcases i with ⟨_|_⟩
  · exact Function.update_self _ _ _
  exact Function.update_of_ne ((by intro h; cases h) : a₁ ≠ a₀) _ _

theorem pair_right (x : X a₀) (y : X a₁) (v : X a₁) :
    Function.update (pairData x y) a₁ v = pairData x v := by
  funext i
  rcases i with ⟨_|_⟩
  · exact Function.update_of_ne ((by intro h; cases h) : a₀ ≠ a₁) _ _
  exact Function.update_self _ _ _

def split (K : Type u) [Field K] (X : Side.{u} → Type u)
    [∀ i, AddCommGroup (X i)] [∀ i, Module K (X i)] :
    (⨂[K] i, X i) →ₗ[K] (X a₀ ⊗[K] X a₁) :=
  PiTensorProduct.lift {
    toFun := fun x ↦ x a₀ ⊗ₜ[K] x a₁
    map_update_add' := by
      rintro _ m ⟨_|_⟩ x y
      · simp only [show (⟨false⟩ : Side.{u}) = a₀ from rfl,Function.update_self,
          Function.update_of_ne ((by intro h; cases h) : a₁ ≠ a₀),add_tmul]
      simp only [show (⟨true⟩ : Side.{u}) = a₁ from rfl,Function.update_self,
        Function.update_of_ne ((by intro h; cases h) : a₀ ≠ a₁),tmul_add]
    map_update_smul' := by
      rintro _ m ⟨_|_⟩ c x
      · simp only [show (⟨false⟩ : Side.{u}) = a₀ from rfl,Function.update_self,
          Function.update_of_ne ((by intro h; cases h) : a₁ ≠ a₀),smul_tmul']
      simp only [show (⟨true⟩ : Side.{u}) = a₁ from rfl,Function.update_self,
        Function.update_of_ne ((by intro h; cases h) : a₀ ≠ a₁),tmul_smul,smul_tmul'] }

def glue (K : Type u) [Field K] (X : Side.{u} → Type u)
    [∀ i, AddCommGroup (X i)] [∀ i, Module K (X i)] :
    (X a₀ ⊗[K] X a₁) →ₗ[K] (⨂[K] i, X i) :=
  TensorProduct.lift {
    toFun x := {
      toFun y := PiTensorProduct.tprod K (pairData x y)
      map_add' y z := by
        simpa only [pair_right] using
          (PiTensorProduct.tprod K (s:=X)).map_update_add (pairData x y) a₁ y z
      map_smul' c y := by
        simpa only [pair_right] using
          (PiTensorProduct.tprod K (s:=X)).map_update_smul (pairData x y) a₁ c y }
    map_add' x v := LinearMap.ext fun y ↦ by
      simpa only [pair_left] using
        (PiTensorProduct.tprod K (s:=X)).map_update_add (pairData x y) a₀ x v
    map_smul' c x := LinearMap.ext fun y ↦ by
      simpa only [pair_left] using
        (PiTensorProduct.tprod K (s:=X)).map_update_smul (pairData x y) a₀ c x }

end Factor
end BUFM.LLC
end
