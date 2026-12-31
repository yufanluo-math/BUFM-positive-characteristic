import AllDepthIntegral
import AllDepthJoint
import CoreBatch10577
import CoreBatch10695
import CoreBatch10579










/-! # The arithmetic conclusions, comparison of lower depths and arbitrary auxiliary exponents

The preceding conjunction is retained with its original twenty-five inputs.
The three arithmetic specializations use that same list, in order.
The remaining theorems keep their own quantified hypotheses.
-/
open Lean HypothesisTransfer
namespace AllDepthCompletion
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
  for src in #[`BUFM.PositiveBG.at_every_split_support,
      `BUFM.PositiveBG.at_every_split_depth,
      `BUFM.PositiveBG.at_every_split_integral] do
    let proof ← ProofRouting.theoremAt env src
    let mut ty := proof.type
    for _ in [:25] do
      unless ty.isForall do throwError "too few arguments at {src}"
      ty := ty.bindingBody!
    claims := claims.push (ty.instantiateRev xs,mkAppN (NumberedGenerator.atU src) xs)
  for src in #[`BUFM.Control.Panel.variable_residue,
      `BUFM.Control.Panel.variableRetained_onto,
      `BUFM.PositiveBG.OrdinaryGroup.PrincipalNeighborhoods.open_variable,
      `BUFM.Control.Adeles.CompactPoints.DiagonalCoordinates.kill_primary,
      `BUFM.Control.Adeles.CompactPoints.DiagonalCoordinates.kill_variable,
      `BUFM.Control.FixedDepth.AnyAux.forms,
      `BUFM.Primes.Marking.Ambient.Projection.LocalIndices.Roster.local_models,
      `BUFM.Primes.Marking.Ambient.Projection.LocalIndices.Roster.family_inputs,
      `BUFM.Primes.Marking.Ambient.Projection.LocalIndices.Roster.at_split_primes,
      `BUFM.Primes.Marking.Ambient.Projection.UnitScalars.DeepAxes.integralShape_deeper,
      `BUFM.Primes.Marking.Ambient.Projection.UnitScalars.DeepAxes.integralShape_kernel,
      `BUFM.Primes.Marking.Ambient.Projection.UnitScalars.DeepAxes.first_unitDelta,
      `BUFM.Primes.Marking.Ambient.Projection.UnitScalars.DeepAxes.first_action,
      `BUFM.Primes.Marking.Ambient.Projection.UnitScalars.DeepAxes.CartanAt.unit_refineAt,
      `BUFM.Primes.Marking.Ambient.Projection.UnitScalars.DeepAxes.CartanAt.unit_depths,
      `BUFM.Primes.Marking.Ambient.Projection.UnitScalars.DeepAxes.CartanAt.unit_actions,
      `BUFM.Control.FixedDepth.Shallow.of_depths,
      `BUFM.Primes.Marking.Ambient.Projection.UnitScalars.DeepAxes.CartanAt.unit_shallow,
      `BUFM.Control.FixedDepth.QuotientValue.downstairs,
      `BUFM.Control.FixedDepth.Cut.shallow_sum,
      `BUFM.Control.FixedDepth.Cut.AcrossQuotient.shallow,
      `BUFM.Control.FixedDepth.Site.integral_transfer,
      `BUFM.Primes.Marking.Ambient.Projection.UnitScalars.DeepAxes.CartanAt.transfer,
      `BUFM.Primes.Marking.Ambient.Projection.UnitScalars.DeepAxes.CartanAt.aux_transfer,
      `BUFM.Primes.Marking.Ambient.Projection.UnitScalars.DeepAxes.transfer_at_units,
      `BUFM.Primes.Marking.Ambient.Projection.UnitScalars.DeepAxes.ThreeCongruences.splittings,
      `BUFM.Primes.Marking.Ambient.Projection.UnitScalars.DeepAxes.variable_three_limits,
      `BUFM.Primes.Marking.Ambient.Projection.UnitScalars.DeepAxes.variable_auxiliary,
      `BUFM.Primes.Marking.Ambient.Projection.UnitScalars.DeepAxes.SplitsAt.units,
      `BUFM.Primes.Marking.Ambient.Projection.UnitScalars.DeepAxes.uniform_splittings,
      `BUFM.Primes.Marking.Ambient.Projection.UnitScalars.DeepAxes.diamond_at,
      `BUFM.Primes.Marking.Ambient.Projection.UnitScalars.DeepAxes.Sublevels.free_above,
      `BUFM.Primes.Marking.Ambient.Projection.UnitScalars.DeepAxes.AllSublevels.free_eventually,
      `BUFM.Primes.Marking.Ambient.Projection.UnitScalars.DeepAxes.FreeEventually.raw,
      `BUFM.Primes.Marking.Ambient.Projection.UnitScalars.DeepAxes.all_away_flags,
      `BUFM.Primes.Marking.Ambient.Projection.UnitScalars.DeepAxes.ActualLimit.coherent,
      `BUFM.Primes.Marking.Ambient.Projection.UnitScalars.DeepAxes.OrbitLimit.coherent,
      `BUFM.Primes.Marking.Ambient.Projection.UnitScalars.DeepAxes.AllSublevels.coherent,
      `BUFM.Primes.Marking.Ambient.Projection.UnitScalars.DeepAxes.PairedSublevels.coherent,
      `BUFM.Primes.Marking.Ambient.Projection.UnitScalars.DeepAxes.CoherentPaired.ordinary_bounded,
      `BUFM.Primes.Marking.Ambient.Projection.UnitScalars.DeepAxes.CoherentPaired.ordinary_flags,
      `BUFM.Primes.Marking.Ambient.Projection.LocalIndices.Roster.split_control,
      `BUFM.Primes.Marking.Ambient.Projection.DefiniteCatalogue.spectral.everySplitLevel,
      `BUFM.Primes.Marking.Ambient.Projection.DefiniteCatalogue.everySplitLevel.full,
      `BUFM.Primes.Marking.Ambient.Projection.DefiniteCatalogue.everySplitDepth.coherent,
      `BUFM.Primes.Marking.Ambient.Projection.LocalIndices.Roster.CoherentSplitControl.integral,
      `BUFM.Primes.Marking.Ambient.Projection.UnitScalars.DeepAxes.RawEventually.all_away,
      `BUFM.Primes.Marking.Ambient.Projection.UnitScalars.DeepAxes.FreeEventually.raw_all,
      `BUFM.Primes.Marking.Ambient.Projection.DefiniteCatalogue.everySplitControl.integral] do
    let proof ← ProofRouting.theoremAt env src
    let ls := proof.levelParams.map fun _ ↦ Level.param `u
    let ty := proof.type.instantiateLevelParams proof.levelParams ls
    claims := claims.push (ty,mkConst src ls)
  let (tt,hh) := CommonCheck.pair previous (CommonCheck.conjunction claims)
  register {name := dest, levelParams := [`u], type := bind start tt, value := bind start hh true}
  logInfo m!"Retained the entire previous statement and added {claims.size} assertions."

run_cmd Elab.Command.liftCoreM <|
  package `BUFM.PositiveBG.all_from_all_depths `BUFM.PositiveBG.all_at_every_level

end AllDepthCompletion



