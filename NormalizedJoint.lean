import UniformPencilImage
import CoreBatch00673




/-! # Joint proof through the positive-word support in the normalized ring

All seven statements on the maximal field and the complete earlier
conjunction are derived through the normalized component comparison.
The final statements retain the arithmetic specialization at each
step. Only applications whose proof terms change are rebuilt.
-/
open Lean HypothesisTransfer

namespace NormalizedApplication
set_option autoImplicit false
set_option maxHeartbeats 1700000000
set_option maxRecDepth 32768

def changed : Array (Name × Name) := #[
  (`BUFM.PositiveBG.torsion_from_local_sequence, `BUFM.PositiveBG.torsion_from_normalized_support),
  (`BUFM.PositiveBG.away_from_local_sequence, `BUFM.PositiveBG.away_from_normalized_support),
  (`BUFM.PositiveBG.separated_torsion_from_local_sequence, `BUFM.PositiveBG.separated_torsion_from_normalized_support),
  (`BUFM.PositiveBG.separated_away_from_local_sequence, `BUFM.PositiveBG.separated_away_from_normalized_support),
  (`BUFM.PositiveBG.chosen_from_local_sequence, `BUFM.PositiveBG.chosen_from_normalized_support),
  (`BUFM.PositiveBG.separated_chosen_from_local_sequence, `BUFM.PositiveBG.separated_chosen_from_normalized_support),
  (`BUFM.PositiveBG.universal_from_local_sequence, `BUFM.PositiveBG.universal_from_normalized_support),
  (`BUFM.PositiveBG.all_from_uniform_image, `BUFM.PositiveBG.all_through_normalized_support)]

def oldStep := `BUFM.PureTrace.BUFM.Primes.Marking.Ambient.Projection.layer_comparison
def newStep := `BUFM.Primes.Marking.Ambient.Projection.layer_comparison_on_cut

open NumberedGenerator in
def package (origin dest : Name) : CoreM Unit := do
  let env ← getEnv
  let prev ← theoremAt env origin
  let (start,old) := expose prev.type `normalized
  let xs := start.map (·.x)
  unless xs.size == 25 do throwError "wrong initial context"
  let previous : Result := (old,mkAppN (NumberedGenerator.atU prev.name) xs)
  let mut cursor ← NumberedGenerator.select (← NumberedGenerator.select previous false) false
  for _ in [:7] do cursor ← NumberedGenerator.select cursor true
  let supp ← NumberedGenerator.select cursor false
  unless supp.1.isAppOfArity `BUFM.CommonProof.FieldSupplements 27 do
    throwError "unexpected field list"
  let ys := supp.1.getAppArgs
  let bridge ← theoremAt env `BUFM.CommonProof.transfer
  let trace := stripFront (mkAppN (mkApp2 bridge.value Q K) ys)
  unless trace.getAppFn == K && trace.getAppNumArgs == 23 do throwError "wrong source system"
  let given := trace.getAppArgs
  let mut claims : Array Result := #[]
  let pieces := #[
    (`BUFM.Primes.Marking.Ambient.Projection.Layers.positive_dimension,
      `BUFM.PositiveBG.trace_dimension_on_cut),
    (`BUFM.Primes.Marking.Ambient.Projection.normalized_supports,
      `BUFM.PositiveBG.supports_on_cut),
    (`BUFM.Primes.Marking.Ambient.Projection.finite_using_positive,
      `BUFM.PositiveBG.terminal_on_cut)]
  for (src,name) in pieces do
    let ((t,h),k,notes) ← NumberedGenerator.specializeLeaf env src given
    unless notes.size ≥ 3 do throwError "incomplete arithmetic specialization at {src}"
    register {name, levelParams := [`u], type := bind start t, value := bind start h true}
    logInfo m!"Applied {name} to the same data. {notes} among {k} arguments."
    claims := claims.push (t,mkAppN (NumberedGenerator.atU name) xs)
  let (tt,hh) := CommonCheck.pair previous (CommonCheck.conjunction claims)
  register {name := dest, levelParams := [`u], type := bind start tt, value := bind start hh true}

/- Recheck the new term with the binder names of the expected statement.
No mathematical premise or declaration type is changed. -/
run_cmd Elab.Command.liftCoreM do
  let t ← ProofRouting.theoremAt (← getEnv) oldStep
  ProofRouting.put {
    name := `BUFM.CheckedStatements.NormalizedJoint, levelParams := t.levelParams, type := t.type,
    value := mkConst newStep (t.levelParams.map Level.param) }

run_cmd Elab.Command.liftCoreM <|
  ProofRouting.rebind oldStep `BUFM.CheckedStatements.NormalizedJoint `BUFM.NormalizedProof changed

run_cmd Elab.Command.liftCoreM <|
  package `BUFM.PositiveBG.all_through_normalized_support `BUFM.PositiveBG.all_from_normalized_support

end NormalizedApplication




