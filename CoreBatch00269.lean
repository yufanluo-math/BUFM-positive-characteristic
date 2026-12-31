import CoreBatch00154
import BUFM.AwayPlace
import Mathlib.RingTheory.Frobenius
import Mathlib.NumberTheory.NumberField.Units.DirichletTheorem
import Positive.GenericFieldData
import CoreBatch00195
import CoreBatch00136
import CoreBatch00118


-- Positive.ArithmeticFrobenius
section





/-! # Arithmetic Frobenius at a prescribed prolongation and finite generation of units -/
noncomputable section
namespace BUFM.Primes.IntegralLevels
open Matrix Module IsLocalRing Reduction
universe u v w
set_option maxHeartbeats 1200000

open NumberField IntermediateField
variable {K : Type u} [Field K] [NumberField K]
    {v : Place K} {l w : RootIdeal K}
set_option synthInstance.maxHeartbeats 160000


theorem frobenius : Catalogue.FrobeniusExists K := by
  intro v w h
  have h₀ : ∃ g : GK K, ∀ x, applyInt g x - x ^ norm v ∈ w := by
    apply simultaneous (P := fun x y ↦ y - x ^ norm v ∈ w)
    intro E _ _
    haveI := NumberField.of_module_finite K E
    haveI := finite_aut E
    haveI := Algebra.isInvariant_of_isGalois' (𝓞 K) K E (𝓞 E)
    haveI : (atFinite E w).IsPrime := h.1.comap _
    haveI := finite_coefficient E h
    obtain ⟨a,ha⟩ := IsArithFrobAt.exists_of_isInvariant (𝓞 K)
      (𝓞 E ≃ₐ[𝓞 K] 𝓞 E) (atFinite E w)
    refine ⟨a,fun x ↦ ?_⟩
    have he : a x - x ^ Nat.card (𝓞 K ⧸ (atFinite E w).under (𝓞 K)) ∈ atFinite E w := ha x
    rw [under E h] at he
    rw [← map_pow,← map_sub]
    exact he
  obtain ⟨g,hg⟩ := h₀
  exact ⟨g,h,fun x ↦ ⟨_,hg x,rfl⟩⟩

theorem units : Monoid.FG (OK K)ˣ :=
  (inferInstance : Monoid.FG (𝓞 K)ˣ)

end BUFM.Primes.IntegralLevels

end
end


-- Positive.DeriveFieldData
section








/-! # Local and global inputs used by the restriction to the cyclotomic kernel -/
noncomputable section
namespace BUFM.PositiveBG
open Matrix Module IsLocalRing Reduction
universe u v w
set_option maxHeartbeats 1200000

open Primes NumberField

theorem FieldTheorems.derive (h : FieldTheorems.{u}) (ht : PrincipalIdeal.{u})
    (hc : Patch.CompleteFinite.{u}) (hn : Geometry.Normalizations.{u}) :
    FieldLaws.{u,u} where
  classBound := h.bounded
  classAway := h.away
  burnside := Density.absolute
  pit := ht
  normalize p _ := FiniteDVR.normalize hn p
  endDensity := Density.image_spanning
  iwasawa p _ := IntegralFlags.iwasawa p
  extensions p _ := FiniteDVR.extensions hc hn p
  residue _ := IntegralLevels.residue_abelian
  conjugate _ := IntegralLevels.transitive
  frobenius _ := IntegralLevels.frobenius
  units _ := IntegralLevels.units
  tame := h.tame
  split := h.split
  ray := h.ray

end BUFM.PositiveBG

end
end
