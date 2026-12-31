import AllDepthReady
import AllDepthRoute
import CoreBatch10577
import CoreBatch10579
import CoreBatch10527







/-! # Simultaneous conclusions including the ordinary modules at all congruence levels

First specialize the two arithmetic assertions to precisely the ordered
arguments of the seven field statements. The remaining assertions record
the quotient maps and their behavior under specialization.
-/
open Lean HypothesisTransfer
namespace AllDepthApplication
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 800000000
set_option maxRecDepth 32768

open NumberedGenerator in
def package (origin dest : Name) : CoreM Unit := do
  let env ← getEnv
  let prev ← theoremAt env origin
  let (start,old) := expose prev.type `normalized
  let xs := start.map (·.x)
  unless xs.size == 25 do throwError "wrong initial context"
  let previous : Result := (old,mkAppN (NumberedGenerator.atU prev.name) xs)
  let mut claims : Array Result := #[]
  for src in #[`BUFM.PositiveBG.control_at_every_marking,
      `BUFM.PositiveBG.ready_at_every_marking] do
    let proof ← ProofRouting.theoremAt env src
    let mut ty := proof.type
    for _ in [:25] do
      unless ty.isForall do throwError "too few arguments at {src}"
      ty := ty.bindingBody!
    claims := claims.push (ty.instantiateRev xs,mkAppN (NumberedGenerator.atU src) xs)
  for src in #[`BUFM.Primes.Marking.Ambient.Projection.DefiniteCatalogue.Ready.compared,
      `BUFM.Primes.Marking.Ambient.Projection.DefiniteCatalogue.restricted.controlAtEveryMarking,
      `BUFM.Primes.Marking.Ambient.Projection.DefiniteCatalogue.controlAtEveryMarking.ready,
      `BUFM.Primes.Marking.Ambient.Projection.DefiniteCatalogue.controlAtEveryMarking.levels,
      `BUFM.Primes.Marking.Ambient.Projection.DefiniteCatalogue.adeles.levels_via_control,
      `BUFM.Primes.Marking.Ambient.Projection.DefiniteCatalogue.onAdeles.control,
      `BUFM.Primes.Marking.Ambient.Projection.UnitScalars.DeepAxes.Realization.control,
      `BUFM.Primes.Marking.Ambient.Projection.UnitScalars.DeepAxes.ControlledRealization.forms,
      `BUFM.Primes.Marking.Ambient.Projection.UnitScalars.DeepAxes.AllAuxiliaries.congruences,
      `BUFM.Primes.Marking.Ambient.Projection.UnitScalars.DeepAxes.AtAuxiliary.all_depths,
      `BUFM.Primes.Marking.Ambient.Projection.UnitScalars.DeepAxes.AtAuxiliary.congruences,
      `BUFM.Primes.Marking.Ambient.Projection.UnitScalars.DeepAxes.AtSeries.all_quotients,
      `BUFM.Primes.Marking.Ambient.Projection.UnitScalars.DeepAxes.AtQuotients.at_units,
      `BUFM.Primes.Marking.Ambient.Projection.UnitScalars.DeepAxes.CartanAt.unit_level,
      `BUFM.Primes.Marking.Ambient.Projection.UnitScalars.DeepAxes.unit_cuts,
      `BUFM.Primes.Marking.Ambient.Projection.UnitScalars.DeepAxes.unit_window,
      `BUFM.Primes.Marking.Ambient.Projection.UnitScalars.DeepAxes.all_unit_levels,
      `BUFM.Primes.Marking.Ambient.Projection.UnitScalars.DeepAxes.back_to_units,
      `BUFM.Primes.Marking.Ambient.Projection.UnitScalars.DeepAxes.back_to_weight,
      `BUFM.Primes.Marking.Ambient.Projection.UnitScalars.DeepAxes.deep_unit_levels,
      `BUFM.Primes.Marking.Ambient.Projection.UnitScalars.DeepAxes.unitsToWeight_lower,
      `BUFM.Primes.Marking.Ambient.Projection.UnitScalars.DeepAxes.weightToUnits_matrix,
      `BUFM.Primes.Marking.Ambient.Projection.UnitScalars.DeepAxes.weightToUnits_lower,
      `BUFM.Primes.Marking.Ambient.Projection.UnitScalars.DeepAxes.unitTower_cofinal,
      `BUFM.Primes.Marking.Ambient.Projection.UnitScalars.DeepAxes.unit_geometricChange,
      `BUFM.Primes.Marking.Ambient.Projection.UnitScalars.DeepAxes.unit_inverse_limit,
      `BUFM.Primes.Marking.Ambient.Projection.UnitScalars.DeepAxes.AtUnits.actual_limit,
      `BUFM.Primes.Marking.Ambient.Projection.UnitScalars.DeepAxes.ActualLimit.along,
      `BUFM.Control.FixedDepth.Ray.specialize,
      `BUFM.Control.FixedDepth.Cut.changeAt,
      `BUFM.Control.FixedDepth.Cut.geometricChange,
      `BUFM.Control.FixedDepth.Cut.compatible_iff_sum,
      `BUFM.Control.FixedDepth.Cut.values_refined,
      `BUFM.Control.FixedDepth.Cut.sameStage_eq_sum,
      `BUFM.Control.FixedDepth.Cut.adjacent_eq_compare,
      `BUFM.Control.FixedDepth.Cut.window_eq_change,
      `BUFM.Control.FixedDepth.Link.transition_over,
      `BUFM.InverseBases.Specialization.equiv_unique,
      `BUFM.InverseBases.Over.specialize,
      `BUFM.InverseBases.Over.independent,
      `BUFM.InverseBases.Over.changeOfKernel,
      `BUFM.InverseBases.Over.cofinal,
      `BUFM.InverseBases.Over.cofinalSections_evaluate,
      `BUFM.InverseBases.Over.cofinal_square] do
    let proof ← ProofRouting.theoremAt env src
    let ls := proof.levelParams.map fun _ ↦ Level.param `u
    let ty := proof.type.instantiateLevelParams proof.levelParams ls
    claims := claims.push (ty,mkConst src ls)
  let (tt,hh) := CommonCheck.pair previous (CommonCheck.conjunction claims)
  register {name := dest, levelParams := [`u], type := bind start tt, value := bind start hh true}
  logInfo m!"Retained the entire previous statement and added {claims.size} assertions."

run_cmd Elab.Command.liftCoreM <|
  package `BUFM.PositiveBG.all_through_all_depths `BUFM.PositiveBG.all_from_all_depths

end AllDepthApplication






