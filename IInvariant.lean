import CoreBatch10650
import CoreBatch10687
import IExtend




set_option autoImplicit false
set_option Elab.async false
set_option linter.unusedSectionVars false
noncomputable section
namespace BUFM.Periods.FilteredDescent
open scoped Classical TensorProduct
open Module Matrix
universe u v w x y
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 165000
namespace Enlargement
open TensorProduct
variable {K B V : Type u} [Field K] [Field B] [Algebra K B]
    [AddCommGroup V] [Module K V]
    {σ : K ≃+* K} {τ : B ≃+* B} {ψ : V →ₛₗ[σ.toRingHom] V}
    {U : Submodule K V} {W : Submodule B (B ⊗[K] V)}

variable {G : Type w} [Group G] [Fintype G] [CharZero B]
    [FiniteDimensional K V] {ρ : G →* (B ≃ₐ[K] B)}
    {e : ∀ a, τ (algebraMap K B a) = algebraMap K B (σ a)}

attribute [local instance] surj

theorem conjugate_invariant (ρ : G →* (B ≃ₐ[K] B)) (W : Submodule B (B ⊗[K] V)) :
    ∀ γ z, z ∈ Finset.univ.sup (fun g ↦ conjugate (ρ g) W) →
      change (ρ γ) V z ∈ Finset.univ.sup (fun g ↦ conjugate (ρ g) W) := by
  intro γ
  let Z := fun g ↦ conjugate (ρ g) W
  suffices h : Finset.univ.sup Z ≤ (Finset.univ.sup Z).comap (semiChange (ρ γ) V) from
    fun _ hz ↦ h hz
  apply Finset.sup_le
  intro g _
  apply Submodule.map_le_iff_le_comap.mp
  change conjugate (ρ γ) (conjugate (ρ g) W) ≤ _
  rw [conjugate_mul,←map_mul]
  exact Finset.le_sup (f:=Z) (Finset.mem_univ (γ*g))

theorem invariant_top (hρ : ∀ x : B, (∀ γ, ρ γ x = x) → ∃ c : K, x=algebraMap K B c)
    (hm : ∀ γ z, z ∈ W → change (ρ γ) V z ∈ W) (hW : W ≠ ⊥)
    (hs : ∀ U : Submodule K V, (∀ x∈U, ψ x∈U) → U=⊥ ∨ U=⊤)
    (hp : ∀ z∈W, extend e ψ z∈W) : W=⊤ := by
  obtain ⟨x,hx,hm⟩ := invariant_nonzero hρ hm hW
  let U := (W.restrictScalars K).comap (TensorProduct.mk K B V 1)
  have hu : ∀ x∈U, ψ x∈U := by
    intro y hy
    have hy' : extend e ψ ((1:B) ⊗ₜ[K] y) ∈ W := hp _ hy
    rw [extend_tmul,map_one] at hy'
    exact hy'
  rcases hs U hu with he|he
  · have hx' : x∈U := hm
    rw [he] at hx'
    exact False.elim (hx hx')
  apply top_unique
  rw [←Submodule.baseChange_top (R:=K) (A:=B) (M:=V),←he]
  apply Submodule.span_le.mpr
  rintro _ ⟨y,hy,rfl⟩
  exact hy

#print axioms invariant_top
end Enlargement
end BUFM.Periods.FilteredDescent
end
