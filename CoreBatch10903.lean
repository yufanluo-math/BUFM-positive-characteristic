import CoreBatch10894
import CoreBatch10889


-- CyclotomicFromNorm
section



/-! # The cyclotomic norm law for the reciprocity data already used in the comparison -/
noncomputable section
namespace BUFM.PositiveBG
open Reduction Primes IsLocalRing InductionDomain IsolatingPrime
universe u
set_option maxHeartbeats 6500000

open SinglePlace LaunchAny LaunchAny.AuxiliaryCM LaunchAny.AuxiliaryCM.Realization
open Dwork.Binary AuxiliaryPrime


set_option synthInstance.maxHeartbeats 800000

open BaseChange.Satake.Cuspidal Crystalline
open Published

open PlaceRing.DirectArtin

theorem cyclotomic_from_norm_classes
    (d : PlaceRing.DirectArtin.FiniteComparison.FiniteExtensions.Independent.EveryField.{u})
    (B : ∀ (K : Type u) [Field K] [NumberField K],
      LocalWD.Infinity.Global.NormClasses.ClassFieldTheorems d.theorems.fields.allFields K)
    (C : ∀ (K : Type u) [Field K] [NumberField K], Chebotarev K) :
    OrdinaryGrading.CyclotomicNorm d.theorems.fields.allFields.family.inertiaSystem := by
  let P := d.theorems.fields.allFields
  have t : P.FiniteNorm := d.theorems.fields.test.norm
  have N : ∀ (K : Type u) [Field K] [NumberField K], LocalWD.Infinity.Global.NormTheorem P K :=
    fun K _ _ ↦ ((B K).normGroups d.theorems.fields.test).fixed t
  let R := LocalSymbols.assembled
    (LocalWD.Infinity.Global.finite (LocalWD.Infinity.Global.forget N)) C
  intro K _ _ p _ v g
  exact Induction.GlobalArtin.Cyclotomy.norm_law (PlaceRing.DirectArtin.Global P.family R) C v g

end BUFM.PositiveBG
end

end


-- NormalizedLocalUnit
section


/-! # Density of a finite-level Artin map and uniqueness of the normalized character -/
noncomputable section
namespace BUFM.PositiveBG.PlaceRing.DirectArtin
open Primes NormSymbol Reduction IsLocalRing
open AlgebraicUnits AlgebraicUnits.Chart
open scoped Classical
universe u
set_option maxHeartbeats 1250000
set_option synthInstance.maxHeartbeats 115000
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

/-- Each finite test is realized by a reciprocity value. Apply compactness to the closure. -/
theorem FiniteLaws.dense (F : FiniteLaws (R:=R)) : DenseRange F.symbol.art := by
  haveI : CompactSpace (Target R) := target_compact
  intro y
  let S : Set (Target R) := closure (Set.range F.symbol.art)
  have hs : IsClosed S := isClosed_closure
  have ht (q : Test (Target R)) : ∃ x ∈ S, q.χ x = q.χ y := by
    obtain ⟨a,rfl⟩ := Global.projection_onto (FractionRing R) y
    obtain ⟨x,hx⟩ := F.localData.onto (cut q).layer ((cut q).layer.res a)
    refine ⟨F.symbol.art x, subset_closure ⟨x,rfl⟩, ?_⟩
    exact (DFunLike.congr_fun (F.evaluations q) x).trans
      (F.localData.toReciprocity.at_restriction q x a hx.symm)
  obtain ⟨t,ht,h⟩ := joint hs.isCompact hs (fun (x : Target R) q ↦ q.χ x)
    evaluated (fun q ↦ q.locally) _ (evaluated y) ht
  exact (detects t y h) ▸ ht

/-- A continuous local unit character is determined by the prescribed units and one prime. -/
theorem FiniteLaws.unit_dual (F : FiniteLaws (R:=R))
    {a : R} {ha : Irreducible a} (X Y : LocalUnit R F.symbol a ha) : X.dual = Y.dual := by
  have hc : X.χ = Y.χ := by
    apply MonoidHom.ext
    intro b
    refine DenseRange.induction_on (p:=fun z ↦ X.χ z = Y.χ z) F.dense b
      (isClosed_eq X.continuous Y.continuous) ?_
    intro x
    obtain ⟨n,u,he⟩ := Local.factors ha x.val x.ne_zero
    let v := Units.map (integralCopy R).symm.toRingHom.toMonoidHom u
    have hx : x = parameterUnit a ha ^ n * unitsInto R v := by
      apply Units.ext
      rw [Units.val_mul,Units.val_zpow_eq_zpow_val]
      refine he.trans ?_
      have hv : (unitsInto R v).val = u.val.val :=
        congrArg Subtype.val ((integralCopy R).apply_symm_apply u.val)
      rw [hv]
      rfl
    rw [hx,map_mul,map_zpow,map_mul,map_mul,map_zpow,map_zpow,
      X.uniformizer,Y.uniformizer,X.units,Y.units]
  unfold LocalUnit.dual
  rw [hc]

end Independent
end FiniteExtensions
end FiniteComparison
end BUFM.PositiveBG.PlaceRing.DirectArtin
end

end
