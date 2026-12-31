import KTPieceStar
import KTTransferClasses
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1200000
set_option linter.unusedSectionVars false
noncomputable section
namespace BUFM.Jacquet.Transpose.Regular
open scoped Classical
open IsLocalRing Polynomial
universe u v w

open Module Matrix
variable {K : Type u} [Field K] {ι : Type v} [Fintype ι] [DecidableEq ι]
  {A X₁ Y₁ : Matrix ι ι K}

open BUFM.PositiveBG.Hermitian BUFM.PositiveBG.Hermitian.Twisted
variable {σ : K ≃+* K} {g : GL ι K}

open scoped ComplexOrder ComplexConjugate
variable (hσ : Function.Involutive σ) (hg : g ∈ subgroup σ ι) (h : g.val.charpoly.Separable)
variable [NumberField K] (hK : genuine σ) (I : Factors g.val)

def decompose (h : g.val.charpoly.Separable) : UnitsAt g ≃* ∀ J : Factors g.val, (Piece J)ˣ :=
  (Units.mapEquiv (splitRing h).toMulEquiv).trans
  { toFun u J := ⟨u.val J,u.inv J,congrFun u.val_inv J,congrFun u.inv_val J⟩
    invFun z := ⟨fun J ↦ (z J).val,fun J ↦ (z J).inv,
      funext fun J ↦ (z J).val_inv,funext fun J ↦ (z J).inv_val⟩
    left_inv _ := rfl
    right_inv _ := rfl
    map_mul' _ _ := rfl }

def component (I : Factors g.val) : UnitsAt g →* (Piece I)ˣ :=
  Units.map (project I).toMonoidHom

theorem decompose_apply (a : UnitsAt g) :
    decompose h a I = component I a := rfl

def cc (τ : K ≃+* K) : Kˣ →* Kˣ := Units.map τ.toMonoidHom

def unitNorm (τ : K ≃+* K) : Kˣ →* Kˣ := MonoidHom.id _ * cc τ

theorem component_bar (a : UnitsAt g) :
    component I (bar hσ hg h a) = cc (pieceStar hσ hg h hK I) (component I a) := rfl

theorem component_norm (a : UnitsAt g) :
    component I (productNorm hσ hg h a) = unitNorm (pieceStar hσ hg h hK I) (component I a) :=
  Units.ext (map_mul (project I) a.val (involution hσ hg h a.val))

theorem component_ext (h : g.val.charpoly.Separable) {a b : UnitsAt g} :
    a = b ↔ ∀ I : Factors g.val, component I a = component I b := by
  rw [← (decompose h).injective.eq_iff,funext_iff]
  rfl

include hK in
theorem related_split (a b : UnitsAt g) :
    related hσ hg h a b ↔ ∀ I : Factors g.val, ∃ u : (Piece I)ˣ,
      unitNorm (pieceStar hσ hg h hK I) u * component I a = component I b := by
  constructor
  · rintro ⟨z,rfl⟩ I
    exact ⟨component I z,by rw [map_mul,component_norm hσ hg h hK]⟩
  · intro he
    choose z hz using he
    obtain ⟨u,rfl⟩ := (decompose h).surjective z
    exact ⟨u,(component_ext h).mpr fun J ↦ by
      rw [map_mul,component_norm hσ hg h hK]; exact hz J⟩

#print axioms related_split
end BUFM.Jacquet.Transpose.Regular
end
