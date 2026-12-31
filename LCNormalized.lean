import CoreBatch18210
import CoreBatch16104




/-! # Geometrically normalized finite symbols over every complete mixed characteristic DVR -/
noncomputable section
namespace BUFM.PositiveBG.PlaceRing.DirectArtin
open Primes NormSymbol Reduction IsLocalRing
open AlgebraicUnits AlgebraicUnits.Chart
open scoped Classical
universe u
set_option maxHeartbeats 5000000
set_option synthInstance.maxHeartbeats 640000
open SinglePlace.Induction
open SinglePlace.BaseChange.Satake.Cuspidal.LocalWD.Infinity.Global
open SinglePlace.BaseChange.Satake.Cuspidal.LocalWD.Infinity
open SinglePlace.BaseChange.Satake.Cuspidal.LocalWD
open IntermediateField InfiniteGalois
attribute [local instance] local_top
variable {R : Type u}
    [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] [IsAdicComplete (maximalIdeal R) R]
    [Finite (ResidueField R)] [CharZero R] [TopologicalSpace R]
    [CompactSpace R] [T2Space R] [IsTopologicalRing R]
open LocalSymbols

namespace FiniteComparison

namespace FiniteExtensions
open Step

open LocalSymbols.Comparison
namespace Independent

namespace Single

open BUFM.LocalNorm
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 6200
set_option linter.unusedSectionVars false

private theorem restrict_value (B : Layer (FractionRing R)) (σ : LocalGroup R) (x : B.E) :
    (B.res σ x).val = σ x.val := by
  have h := Step.commutes (FieldView.fromSubfield B.E) σ x
  rw [FieldView.natural_map] at h
  exact h

theorem normalizedSymbols : NormalizedSymbols.{u} := by
  intro R _ _ _ _ _ _ _ _ _ _ B
  obtain ⟨p, hp, hc, ⟨co⟩⟩ := BUFM.TameGeometry.some_padic_integers R
  letI := co.scalar
  letI := co.extension
  haveI := co.compatible
  haveI := co.finite
  haveI : IsAbelianGalois (FractionRing R) B.E :=
    { toIsGalois := B.gal, is_comm := ⟨B.ab⟩ }
  let e : Iso B := PadicField.abRecEquiv p B.E
  refine ⟨(MulEquiv.inv ((FractionRing R)ˣ ⧸ B.normGroup)).trans e, ?_⟩
  intro S _ _ _ _ _ _ _ _ _ _ j hj f hf h
  letI := f.toAlgebra
  haveI : FiniteDimensional (FractionRing R) (FractionRing S) := hf
  intro J hi β hb y hy
  obtain ⟨γ,hγ,hz⟩ := BUFM.LocalNorm.witness (p := p) J
    (integralModel (p := p) j h (rangeEquiv J)) B.E hy (parameterUnit y hy) rfl
  have he : art e (Units.map (Algebra.norm (FractionRing R)) (parameterUnit y hy)) =
      B.res (J.emb γ) := by
    apply AlgEquiv.ext
    intro z
    apply Subtype.ext
    rw [restrict_value]
    exact (hz z).symm
  have hβ := hi _ (power_difference hγ hb)
  rw [map_mul, map_inv, map_mul, map_inv, mul_inv_eq_one] at hβ
  change e ((QuotientGroup.mk' B.normGroup _)⁻¹) = _
  rw [map_inv]
  exact congrArg Inv.inv (he.trans hβ)



end Single
end Independent
end FiniteExtensions
end FiniteComparison
end BUFM.PositiveBG.PlaceRing.DirectArtin
end

