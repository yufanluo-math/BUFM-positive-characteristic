import HodgeTerms



/-! A free graded family of character lines and its full action. -/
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

open BUFM.Dwork.DualPair.Integral.Diagonal.Ground
open BUFM.Dwork.DualPair.Integral.Diagonal.Ground.Projective
open Module
open scoped TensorProduct

variable {A H G I : Type u} [CommRing A] [CommGroup H] [CommGroup G] [Fintype I]
    {k : ℕ} (w : I → Fin k) (χ : I → G →* A) (f : H →* G)

def scale (i : Fin k) (z : H) : Module.End A ({t // w t = i} → A) where
  toFun x t := χ t.val (f z) * x t
  map_add' x y := funext fun t ↦ mul_add (χ t.val (f z)) (x t) (y t)
  map_smul' a x := funext fun t ↦ mul_left_comm (χ t.val (f z)) a (x t)

def lineAction (i : Fin k) : H →* Module.End A ({t // w t = i} → A) where
  toFun := scale w χ f i
  map_one' := by
    apply LinearMap.ext
    intro x
    funext t
    change χ t.val (f 1) * x t = x t
    rw [map_one,map_one,one_mul]
  map_mul' z z' := by
    apply LinearMap.ext
    intro x
    funext t
    change χ t.val (f (z * z')) * x t = χ t.val (f z) * (χ t.val (f z') * x t)
    rw [map_mul,map_mul,mul_assoc]

def terms (i : Fin k) : Piece A H where
  V := {t // w t = i} → A
  action := lineAction w χ f i

def coordinates : Piece.total (terms w χ f) ≃ₗ[A] (I → A) where
  toFun x t := x (w t) ⟨t,rfl⟩
  invFun x _ t := x t.val
  left_inv := by
    intro x
    funext i
    refine funext fun ⟨t,ht⟩ ↦ ?_
    subst i
    rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem projection_coordinates (i : ℤ) (x : Piece.total (terms w χ f)) (t : I) :
    coordinates w χ f (Piece.projection (terms w χ f) i x) t =
      if i = ((w t).val:ℤ) then coordinates w χ f x t else 0 := by
  change (if i = ((w t).val:ℤ) then x (w t) else 0) ⟨t,rfl⟩ = _
  split <;> rfl

def full : G →* Module.End A (Piece.total (terms w χ f)) :=
  Piece.representation (terms w χ (MonoidHom.id G))

theorem restrict_full (z : H) :
    full w χ f (f z) = Piece.representation (terms w χ f) z := rfl

theorem full_coordinates (z : G) (x : Piece.total (terms w χ f)) (t : I) :
    coordinates w χ f (full w χ f z x) t = χ t z * coordinates w χ f x t := rfl

def specialize (S : Type u) [CommRing S] [Algebra A S] :
    G →* Module.End S (S ⊗[A] Piece.total (terms w χ f)) where
  toFun z := (full w χ f z).baseChange S
  map_one' := by rw [map_one,LinearMap.baseChange_one]
  map_mul' z z' := by rw [map_mul,LinearMap.baseChange_mul]

end BUFM.PoleProof
end

