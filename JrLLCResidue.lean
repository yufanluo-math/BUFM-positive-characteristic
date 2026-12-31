import CoreBatch18104
import CoreBatch10293
import CoreBatch10350





/-! # Transport of the Weil group under an isomorphism of completed fields -/
set_option linter.unusedVariables false
set_option Elab.async false
noncomputable section
namespace BUFM.Primes.Marking.Ambient.Projection
open Matrix Module Reduction PositiveBG PlaceRing
open LocalWeil SinglePlace.BaseChange.Satake.Cuspidal
open scoped Classical
universe u
set_option maxHeartbeats 560000
set_option synthInstance.maxHeartbeats 180000
namespace LocalIndices.Roster.CMFactors
namespace FullComponents.LocalFactors.LocalSupport
open LocalSpace Jacquet.Parabolic LocalWD SupportMatching Control.Steinberg Jacquet.Rect
open LocalWD.LinearLabels LocalWD.LinearLabels.Simultaneous Constituents
open SinglePlace.Induction SinglePlace.Induction.FiniteUnits Infinity
variable {N : Type u} [Field N] [NumberField N] {b : Place N}
    {R₁ : ReciprocitySystem.{u}} {R : LocalWeil.Reciprocity R₁}
    {ι : Type u} [Fintype ι] [LinearOrder ι] {n : ℕ}

namespace LocalLanglands.Level
open Topology Filter Patch IsLocalRing PlaceRing.DirectArtin
open DefiniteCatalogue.Intrinsic.Spherical
variable {F L : Type u} [Field F] [Field L] [NumberField F] [NumberField L]
    {x : Place F} {y : Place L} {d : FractionRing (O y) ≃+* FractionRing (O x)}

open CongruenceTest

open DeligneSL CuspidalBlocks
open PositiveBG.CompletionOne PlaceRing.DirectArtin.AlgebraicUnits
open BUFM.Control.Adeles.SphericalHecke
open LocalLanglands.Journal


namespace Truncated

open Chart
variable {a : O y ≃+* O x} {q : Ω y ≃+* Ω x}


theorem above_symm (hq : aboveMap d q) : aboveMap d.symm q.symm := by
  intro c
  apply q.injective
  rw [RingEquiv.apply_symm_apply, hq, RingEquiv.apply_symm_apply]

theorem carries_integer (ha : Lifts d a) (hq : aboveMap d q) {c : Ω y}
    (h : IsIntegral (O y) c) : IsIntegral (O x) (q c) := by
  apply IsIntegral.map_of_comp_eq a.toRingHom q.toRingHom _ h
  apply RingHom.ext
  intro r
  change algebraMap (O x) (Ω x) (a r) = q (algebraMap (O y) (Ω y) r)
  rw [IsScalarTower.algebraMap_apply (O y) (FractionRing (O y)) (Ω y),
    IsScalarTower.algebraMap_apply (O x) (FractionRing (O x)) (Ω x), hq]
  exact congrArg (algebraMap _ (Ω x)) (ha r).symm

def moveRing (ha : Lifts d a) (hq : aboveMap d q) :
    ValRing (O y) ≃+* ValRing (O x) where
  toFun z := ⟨q z.val,carries_integer ha hq z.property⟩
  invFun z := ⟨q.symm z.val,carries_integer ha.inverse (above_symm hq) z.property⟩
  left_inv z := Subtype.ext (q.symm_apply_apply z.val)
  right_inv z := Subtype.ext (q.apply_symm_apply z.val)
  map_add' z w := Subtype.ext (map_add q z.val w.val)
  map_mul' z w := Subtype.ext (map_mul q z.val w.val)

theorem same_norm (a : O y ≃+* O x) : Primes.norm y = Primes.norm x := by
  have hy : Nat.card (ResidueField (O y)) = Primes.norm y :=
    Nat.card_congr (residue_at y).toEquiv
  have hx : Nat.card (ResidueField (O x)) = Primes.norm x :=
    Nat.card_congr (residue_at x).toEquiv
  rw [← hy,← hx]
  exact Nat.card_congr (ResidueField.mapEquiv a).toEquiv

private theorem residue_move {A B : Type u} [CommRing A] [CommRing B]
    [IsLocalRing A] [IsLocalRing B]
    (r : A ≃+* B) {f : A →+* A} {k : B →+* B} {m : ℕ}
    (h : ∀ x, residue A (f x) = residue A x ^ m) (e : ∀ x, k (r x) = r (f x)) :
    ∀ x, residue B (k x) = residue B x ^ m := by
  intro z
  obtain ⟨z,rfl⟩ := r.surjective z
  have he := congrArg (ResidueField.mapEquiv r) (h z)
  rw [map_pow] at he
  rw [e]
  exact he

theorem action_pow (ha : Lifts d a) (hq : aboveMap d q) {g : Loc y} {m : ℕ}
    (h : PowerAt y g m) : PowerAt x (overLoc hq g) m := by
  letI := integral_local (O y) (ValRing (O y))
  letI := integral_local (O x) (ValRing (O x))
  refine residue_move (moveRing ha hq) (f:=integralAction g)
    (k:=integralAction (overLoc hq g)) (m:=m) h ?_
  intro z
  apply Subtype.ext
  change q (g (q.symm (q z.val))) = q (g z.val)
  exact congrArg (fun c ↦ q (g c)) (q.symm_apply_apply z.val)

end Truncated
end LocalLanglands.Level
end FullComponents.LocalFactors.LocalSupport
end LocalIndices.Roster.CMFactors
end BUFM.Primes.Marking.Ambient.Projection
end
